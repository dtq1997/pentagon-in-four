#!/bin/zsh
set -eu
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:/usr/local/bin:$PATH"
if (( $# )); then
  file=${1:A}
else
  file=$(osascript -e 'POSIX path of (choose file with prompt "选择新构造的原型坐标表")') || exit 0
fi
cd "${0:A:h}/.."
exec python3 update.py "$file"
