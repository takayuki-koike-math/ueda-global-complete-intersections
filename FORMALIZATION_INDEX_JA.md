# 命題 4.1 の形式化を読む

[英語の概要](README.md)　[原稿と Lean の対応表](MANUSCRIPT_MAPPING.md)　[検査対象](Audit.lean)

## どの定理を見るか

[KT3.LaurentFamily.proposition_4_1](lean/Proposition41Framed.lean) は原稿の適合被覆と平行単位枠を固定した形で一様評価を与えます。任意の $\rho_0>0$ に対し、次を満たす $C>0$ と $0<\rho\leq\rho_0$ を選べます。

$
\|h\|_{\mathcal U}\le C\,\|P\|_{\mathcal U\times S^1_\rho}.
$

定数を決めた後に、[近傍上の平坦な遷移関数、正の極次数、正則な分子](lean/FramedSections.lean) を量化します。遷移関数を $Y$ に制限した類が非零で、重なりで $\tau_{jk}q_k-q_j=O(w_j)$ が成り立つことを仮定します。分子を $w_j^\nu$ で割って $q_j$ を作ります。

[上限の定義](lean/ProductSupremum.lean) は開集合上で最大値の存在を要求しません。無限大を許す上限で不等式を証明し、右辺の主部のノルムが有限なら、左辺も有限で通常の実数として不等式が成り立つことを示します。

## 証明の読み順

1. [ProductNumerator](lean/ProductNumerator.lean) で正則な分子から係数と正次数の余りを得ます。[ProductDisc](lean/ProductDisc.lean) と [ProductExtension](lean/ProductExtension.lean) で座標変換を法方向に制限し、[ProductFamily](lean/ProductFamily.lean) で全データに共通の半径を選びます。
2. [LaurentDivide](lean/LaurentDivide.lean) は多変数の Riemann の除去可能特異点定理を適用します。[DivisorGerm](lean/DivisorGerm.lean) で、差商の正則延長、定義方程式の比、最後の座標を指定した積座標を管近傍の議論に渡します。
3. [SobolevForms](lean/SobolevForms.lean) は ANNS の滑らかな切断と束値形式を連続線形同型で同定します。[SobolevMatchMetric](lean/SobolevMatchMetric.lean) と [SobolevMatchFrames](lean/SobolevMatchFrames.lean) で計量と体積密度を構成し、積分内積の一致を証明します。[SobolevFormsOperators](lean/SobolevFormsOperators.lean) では局所試験形式の零延長と台の保存を使います。
4. [ProductEstimate](lean/ProductEstimate.lean) から [NativeGermEstimate](lean/NativeGermEstimate.lean) を通じ、正則化した形式の極限と Stokes の矛盾へ接続します。

## 局所表示と大域化

[余接束](lean/CotangentFiber.lean) を各座標で複素線形汎関数の空間と同定し、[外微分と制限の式](lean/ProductFormRead.lean) を導きます。[誘導計量](lean/InducedMetric.lean) が Kähler であることは任意の正則はめ込みについて証明しています。

[束値形式の座標被覆](lean/FrameCoordinates.lean) と [捩った Dolbeault 作用素](lean/LocalOperatorsFromForms.lean) を構成し、[AdaptedEstimate](lean/AdaptedEstimate.lean) で評価に代入します。主記号の完全性、三つの局所積分の式、外積の行列表示はこの段階で証明済みです。

## 原稿との対応で残る点

[適合座標とイデアル枠](lean/ProductCover.lean)、[内側の被覆と延長領域](lean/ProductExtension.lean)、法束に対応する遷移関数の規格化を与えます。正の冪が延長できないという仮定はユニタリ Čech 類の制限写像で表します。幾何的な法束とこの類の同定、線束の同型条件との対応、抽象的な平坦束から近傍への平坦延長と局所表示を作る過程は、原稿の記述との照合・形式化が残っています。

## 検証

[再検証の手順](README.md#reproducing-the-checks) に従ってください。公理検査では証明に用いた公理を調べます。定理の引数に残っている幾何的な仮定は、各定理の型で確認できます。
