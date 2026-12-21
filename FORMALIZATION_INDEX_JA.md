# 命題 4.1 の形式化を読む

[英語の概要](README.md)　[原稿と Lean の対応表](MANUSCRIPT_MAPPING.md)　[検査対象](Audit.lean)

## どの定理を見るか

[KT3.LaurentFamily.uniform_all_sections](lean/AllSections.lean) が現時点の到達点です。命題 4.1 の一様評価を、適合座標や局所枠などの入力のもとで証明しています。原稿の仮定だけからこれらの入力をすべて構成する作業が残っています。

結論の [ProductCover.Bound](lean/ProductInput.lean) では、先に正数 $C,\rho$ を選びます。その後で次のデータを任意に取ります。

- 被覆上の非自明なユニタリ平坦類を表すコサイクル
- 正の極次数 $\nu$
- 局所表示 $q_j$ と正則な分子 $w_j^\nu q_j$
- 重なりでの条件 $\tau_{jk}q_k-q_j=O(w_j)$

主部の円周上の上界を $M$ とすると、すべての $j$ と $p\in U_j$ について $|h_j(p)|\le CM$ が従います。一様性はこの量化の順序に現れています。

## 証明の読み順

1. [ProductNumerator](lean/ProductNumerator.lean) で正則な分子から係数と正次数の余りを得ます。[ProductDisc](lean/ProductDisc.lean) と [ProductExtension](lean/ProductExtension.lean) で座標変換を法方向に制限し、[ProductFamily](lean/ProductFamily.lean) で全データに共通の半径を選びます。
2. [LaurentDivide](lean/LaurentDivide.lean) は多変数の Riemann の除去可能特異点定理を適用します。[DivisorGerm](lean/DivisorGerm.lean) で、差商の正則延長、定義方程式の比、最後の座標を指定した積座標を管近傍の議論に渡します。
3. [SobolevForms](lean/SobolevForms.lean) は ANNS の滑らかな切断と束値形式を連続線形同型で同定します。[SobolevMatchMetric](lean/SobolevMatchMetric.lean) と [SobolevMatchFrames](lean/SobolevMatchFrames.lean) で計量と体積密度を構成し、積分内積の一致を証明します。[SobolevFormsOperators](lean/SobolevFormsOperators.lean) では局所試験形式の零延長と台の保存を使います。
4. [ProductEstimate](lean/ProductEstimate.lean) から [NativeGermEstimate](lean/NativeGermEstimate.lean) を通じ、正則化した形式の極限と Stokes の矛盾へ接続します。

## 残っている入力

[適合座標とイデアル枠](lean/ProductCover.lean)、その延長と法束の規格化、[余接枠の変換・外微分・制限の式](lean/ProductCotangent.lean)、[実座標と束値形式の枠の対応](lean/SobolevFormsFrames.lean)、体積保存、三つの局所積分の式、捩った微分と外積の係数表示が主な入力です。平坦束と有理型切断の幾何的な定式化からコサイクル表示に移る部分も確認が必要です。

## 検証

[再検証の手順](README.md#reproducing-the-checks) に従ってください。公理検査では証明に用いた公理を調べます。定理の引数に残っている幾何的な仮定は、各定理の型で確認できます。
