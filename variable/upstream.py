"""获取 Result V 在指定提交的 Lean 源码，兼容 Git 的 SHA-256 对象库。"""

from pathlib import Path
import subprocess
import tempfile


BASE = Path(__file__).resolve().parent
URL = "https://github.com/Shagai/erdos406-results.git"
REV = "a808d8cf193e5c6716de34ad1e983f87ee176b6ff5ea7a113d127e16f5d8b82b"
LEAN_DIR = "results/005-sparse-powers/lean"
TREE = "b241c4f5dcfd56ff345bc417691527eacdb9e45326ef16a0f79111a74ca1b077"


def git(path, *args):
    cmd = ["git", "-c", "core.longpaths=true", "-C", str(path), *args]
    return subprocess.check_output(cmd, text=True).strip()


def check(path):
    if not (path/".git").is_dir() or not (path/LEAN_DIR/"Ternary.lean").is_file():
        raise ValueError(f"Incomplete checkout at {path}")
    if git(path, "rev-parse", "HEAD") != REV:
        raise ValueError(f"Unexpected upstream revision at {path}")
    if git(path, "rev-parse", f"HEAD:{LEAN_DIR}") != TREE:
        raise ValueError(f"Unexpected Lean tree at {path}")
    if git(path, "status", "--porcelain", "--", LEAN_DIR):
        raise ValueError(f"Local changes in {path/LEAN_DIR}")


def main():
    parent = BASE/".upstream"
    target = parent/"cv"
    parent.mkdir(exist_ok=True)
    if not target.exists():
        # 先完成并校验新检出，已有目录始终只读。
        with tempfile.TemporaryDirectory(dir=parent) as temp:
            stage = Path(temp)/"cv"
            stage.mkdir()
            git(stage, "init", "--quiet", "--object-format=sha256")
            git(stage, "remote", "add", "origin", URL)
            git(stage, "sparse-checkout", "init", "--cone")
            git(stage, "sparse-checkout", "set", LEAN_DIR)
            git(stage, "fetch", "--depth=1", "--no-tags", "--filter=blob:none",
                "origin", REV)
            git(stage, "checkout", "--quiet", "--detach", REV)
            check(stage)
            stage.rename(target)
    check(target)
    print("Verified Result V", REV)
    print("Lean tree", TREE)


if __name__ == "__main__":
    main()
