# Ueda-type linearization of global complete intersections in compact Kähler manifolds

このリポジトリは、Takayuki Koike と Masakazu Takakura のプレプリント *Ueda-type linearization of global complete intersections in compact Kähler manifolds*（[arXiv:2612.34962](https://arxiv.org/abs/2612.34962)）の Lean 4 による補足資料です。数学的な主張と証明については、まず論文をご参照ください。

Lean による形式化は論文の主要な証明方針に沿っています。小池は ChatGPT および Codex と、論文の証明の進め方や、そこで使う既知の結果について議論しました。OpenAI Codex が完成した原稿と小池の指示に基づいて Lean コードを生成し、ChatGPT が解説資料の作成を補助しました。

この補足資料を作成した時点で、小池はまだ Lean のコードを自力で読むことができませんでした。そのため、Lean で定式化された命題とその証明の確認にあたっては、ChatGPT と Codex による検査結果の報告に依拠しました。

## 論文の定理と Lean の対応

**定理1.1** では、連結コンパクト Kähler 多様体 $X$ 上の正則線束 $L$ と、その $r>0$ 本の大域正則切断を考えます。共通零点集合 $Y$ は正の次元の連結な滑らかな部分多様体で、切断は $Y$ に沿って横断的に消えるとします。$L|_Y$ がユニタリ平坦で $(Y,X)$ が無限型ならば、$L$ は $Y$ のある近傍でユニタリ平坦です。

定理1.1と系1.2・1.3の最終的な Lean の定式化には、論文の幾何学的なデータを与えます。**証明に使う既知の定理を追加の仮定として与える必要はありません。** 例えば、命題3.1が仮定する超曲面の場合の主張は、定理1.1の証明の中で用意します。

[英語版](README.md) · [全18項目と宣言名](MANUSCRIPT_MAPPING.md#numbered-statements) · [各節の証明と仮定](PROOF_GUIDE_JA.md) · [検証手順](#検証手順)

| 原稿 | 読み始めるファイル |
| --- | --- |
| 定理1.1、系1.2 | [余次元を横断性から導く主定理](lean/CINormalFormula.lean) と [超曲面の標準切断を使う系](lean/Corollary12.lean) |
| 系1.3 | [与えた横断的な交叉曲線](lean/Corollary13Curve.lean) と [一般の元の選択を含む定式化](lean/Corollary13Complete.lean)。後者の開稠密性は複素位相に関するものです。 |
| §2 | [例2.1](lean/DPExample21.lean)・[補題2.2](lean/Lemma22.lean)・[定義2.3](lean/CIFiniteType.lean)・[補題2.4](lean/Lemma24Ambient.lean)・[補題2.5](lean/SliceRadialFactor.lean) |
| §3 | [命題3.1](lean/CanonicalReduction.lean)・[補題3.2](lean/SliceCompact.lean)・[補題3.3](lean/Lemma33.lean) |
| §4 | [命題4.1](lean/Proposition41Geometric.lean)・[補題4.2](lean/Lemma42.lean)・[補題4.3](lean/CLPTIdeal.lean)・[補題4.4](lean/PanelNormalization.lean) |
| §5 | [系5.1](lean/MainSemipositive.lean)・[補題5.2と命題5.3](lean/DPFlagResults.lean) |

**系1.2** は正の次元の連結な滑らかな閉超曲面の場合です。法束がユニタリ平坦で対が無限型ならば、因子束 $[Y]$ は $Y$ のある近傍でユニタリ平坦です。

**系1.3** では、$n\ge 2$ 次元の滑らかな射影多様体上で、豊富な線束 $F$ が $K^{-1}\cong F^{\otimes(n-1)}$ を満たし、最高自己交叉数が1であるとします。上の表の一つ目の定式化では $n-1$ 個の元の横断的な交叉曲線とその上の点、ブローアップの座標を与えます。二つ目では一般の元と座標の選択も行います。どちらも曲線上の**任意の点**でブローアップした多様体の反標準束が半正値であることを示します。

**系5.1** では、主定理と同じ仮定の下で、$L$ に滑らかな Hermitian 計量を構成します。曲率は $X$ 全体で半正値で、$Y$ のある近傍では零です。

## 証明の読み方

- [補題2.4](lean/Lemma24Ambient.lean) では、無限型を示す系の被覆を次数ごとに変えられます。さらに $L|_Y$ が非捩れならば、固定した適合被覆で形式逆変換の係数が一意に決まります。
- [命題3.1](lean/CanonicalReduction.lean) は標準切断を使う系1.2に帰着します。非捩れの場合にはスライス上の収束から、もとの法変数の共通多重円板で収束を得ます。[有限位数の場合](lean/K2Torsion.lean) には逆変換を正規化します。
- 法束のどの正の冪も $X$ 上のユニタリ平坦線束に延長しない場合、[命題4.1](lean/Proposition41Geometric.lean) が収束証明の鍵です。平行枠で比べた局所有理型切断の差が $Y$ に沿って一次以上消えるとき、定数項を主部で評価します。定数は非自明なユニタリ平坦係数線束と極の次数によらずに取れます。[延長する場合](lean/CLPTExtension.lean) は別に扱います。
- §5では半正値な計量を構成します。del Pezzo 多様体への応用では、[補題5.2と命題5.3](lean/DPFlagResults.lean) が捩れの場合に必要な消滅と大域生成を与えます。

[各節の証明と仮定](PROOF_GUIDE_JA.md) には、無限型や法束の定義、原稿と証明経路が異なる箇所も記しています。引用文献については、本論文で使う範囲を扱っています。

## 検証手順

Linux または WSL で Git、Python 3.10 以降、[Elan](https://github.com/leanprover/elan) を用意します。[Lean の版](lean-toolchain) は `4.37.0-rc1` です。[Lake の直接の依存先](lakefile.toml)は [ANNS v0.89.0](https://github.com/takayuki-koike-math/anns-lean/tree/113fc6c5c06e11cce6272a2432dfe3c3284423e9)（`113fc6c5c06e11cce6272a2432dfe3c3284423e9`）だけです。mathlib の版も [依存先の一覧](lake-manifest.json)で固定しています。

Oka、[特異曲線の補足資料に由来する補助モジュール](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/docs/UEDA_SOURCES.md)、[Siegel の優級数評価](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/ANNS/ChapterII/Siegel/GeneralMajorantConvergence.lean)は ANNS に収録されており、別途インストールする必要はありません。[9点爆発の用例](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/docs/papers/nine/NinePoint.lean)は本論文の成果を利用する独立の応用です。ANNS 本体と本論文の証明はこの用例を読み込みません。

```sh
git clone https://github.com/takayuki-koike-math/ueda-global-complete-intersections.git
cd ueda-global-complete-intersections
python3 verify.py --check
export LEAN_NUM_THREADS=4
lake exe cache get
lake build PaperImports
LEAN_NUM_THREADS=1 lake env python3 verify.py -j 2 --output .build/lean
lake env sh -c 'LEAN_PATH="$PWD/.build/lean:$LEAN_PATH" lean Inspect.lean'
```

- `--check` は依存先の一覧にある ANNS の版、ソースのハッシュ、インポートと検査対象の一覧をオフラインで検査します。論文内の読み込み関係に循環がないことと、[定理1.1と系1.2](PROOF_GUIDE_JA.md)の証明モジュールが互いを間接的にも読み込まないことを確認します。この時点では Lean は実行しません。
- mathlib のキャッシュを取得した後、`lake build PaperImports` が[外部依存先](PaperImports.lean)をビルドします。初回は数時間かかることがあります。メモリが限られる場合は最初の `LEAN_NUM_THREADS` を小さくして、検証には `-j 1` を指定できます。
- [verify.py](verify.py) が本論文の1,367モジュールを依存順にコンパイルし、[Audit.lean](Audit.lean) の4,160件の公理検査を行います。結果は `.build/audit.log` に保存されます。再実行時は新しい出力先を指定します。`--output` を省略すると一時ディレクトリを使うため、次の型表示用にファイルは残りません。
- 最後のコマンドで [Inspect.lean](Inspect.lean) の型と公理の例を表示します。例えば定理1.1については次の宣言を確認できます。

```lean
import CINormalFormula

#check KT3.CI.main_linearization_of_transverse
#print axioms KT3.CI.main_linearization_of_transverse
```

ANNS v0.89.0 への移行時には、検証済みの依存先を使って論文の全1,367モジュールを再コンパイルしました。公理検査4,160件はすべて下記の標準3公理の範囲内で、公開宣言の型は移行前と一致しました。定理1.1と系1.2について証明の依存先をたどり、両方が第4節の `KT3.CI.non_torsion_extension` を使い、互いの結論に依存しないことも確認しました。[9点のブローアップの用例](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/docs/papers/nine/NinePoint.lean)は、論文側の検証後に別途コンパイルしました。

検証に成功すると `Verified 1367 modules and 4160 axiom reports.` と表示されます。本論文のモジュールの検査では警告もエラーとして扱います。以前の版から移行する場合は、古いビルド済みファイルの混入を防ぐため、上記の手順で新しいディレクトリに取得してください。

公理検査で許容するのは `propext`、`Classical.choice`、`Quot.sound` です。定理の仮定は型に現れます。論文と Lean の命題が対応しているかどうかは、仮定と結論を読み比べて数学的に判断する必要があります。

## 研究助成

論文では、小池に対する JSPS 科研費（JP23K03119）と髙倉に対する JST SPRING（JPMJSP2156）の支援に謝意を表しています。

Lean による形式化については、さらに文部科学省の SPReAD（JPMXP1726263378）の支援に謝意を表します。[英語版の助成情報](README.md#funding) もご参照ください。

## ライセンス

このリポジトリ独自の Lean および Python のソースファイルには [Apache License 2.0](LICENSE) が適用されます。外部ライブラリには、それぞれのライセンスが適用されます。
