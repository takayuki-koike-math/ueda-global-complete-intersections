# 命題 4.1 の形式化を読む

[英語の概要](README.md)　[原稿と Lean の対応表](MANUSCRIPT_MAPPING.md)　[検査対象](Audit.lean)

## どの定理を見るか

[KT3.LaurentFamily.proposition_4_1_geometric](lean/Proposition41Geometric.lean) は §2 の積座標被覆を固定し、法束の平坦性、係数線束の平坦延長と局所枠の存在、一様評価をまとめて与えます。任意の $\rho_0>0$ に対して $C>0$ と $0<\rho\leq\rho_0$ を選び、$\rho$ を積座標の半径より小さくできます。

$$
\|h\|_{\mathcal U}\le C\,\|P\|_{\mathcal U\times S^1_\rho}.
$$

定数を選んだ後で、任意の非自明なユニタリ平坦線束 $E$、その平坦延長と平行単位枠、正の極次数 $\nu$、[局所切断](lean/ProductPoleSections.lean) を取ります。重なりで $\tau_{jk}q_k-q_j=O(w_j)$ を仮定します。[ProductPoleOverlap](lean/ProductPoleOverlap.lean) は、これがテンソル積の枠で比較した正則な分子の差が $\nu+1$ 次以上で消えることと同値だと示します。

[上限の定義](lean/ProductSupremum.lean) は開集合上で最大値の存在を要求しません。無限大を許す上限で不等式を証明し、右辺の主部のノルムが有限なら、左辺も有限で通常の実数として不等式が成り立つことを示します。

## 線束から局所表示へ

[IntrinsicNormal](lean/IntrinsicNormal.lean) は $T_X|_Y/T_Y$ を正則線束として構成し、イデアル線束の双対の制限と同定します。[IntrinsicNormalParallel](lean/IntrinsicNormalParallel.lean) は $dw_j$ で定まる局所枠の変換則を示します。[NormalCharacter](lean/NormalCharacter.lean) はこの法束の類を同定し、正のテンソル冪が平坦線束の制限と同型にならない条件を Čech 類の条件と両方向に結びます。

[FlatLineExtension](lean/FlatLineExtension.lean) では、管近傍の連続な射影で局所定数層の類を引き戻し、その類から正則平坦線束を作ります。[FlatUnion](lean/FlatUnion.lean) が制限の同型を確認し、[ProductFlatLift](lean/ProductFlatLift.lean) が各積領域で平行枠を与えます。[ProductPoleFrame](lean/ProductPoleFrame.lean) は $\widetilde E\otimes (\mathcal I_Y^\vee)^{\otimes\nu}$ の局所切断と正則な分子の間の全単射です。

## 証明の読み順

1. [ProductNumerator](lean/ProductNumerator.lean) で正則な分子から係数と正次数の余りを得ます。[ProductDisc](lean/ProductDisc.lean) と [ProductExtension](lean/ProductExtension.lean) で座標変換を法方向に制限し、[ProductFamily](lean/ProductFamily.lean) で全データに共通の半径を選びます。
2. [LaurentDivide](lean/LaurentDivide.lean) は多変数の Riemann の除去可能特異点定理を適用します。[DivisorGerm](lean/DivisorGerm.lean) で、差商の正則延長、定義方程式の比、最後の座標を指定した積座標を管近傍の議論に渡します。
3. [SobolevForms](lean/SobolevForms.lean) は ANNS の滑らかな切断と束値形式を連続線形同型で同定します。[SobolevMatchMetric](lean/SobolevMatchMetric.lean) と [SobolevMatchFrames](lean/SobolevMatchFrames.lean) で計量と体積密度を構成し、積分内積の一致を証明します。[SobolevFormsOperators](lean/SobolevFormsOperators.lean) では局所試験形式の零延長と台の保存を使います。
4. [ProductEstimate](lean/ProductEstimate.lean) から [NativeGermEstimate](lean/NativeGermEstimate.lean) を通じ、正則化した形式の極限と Stokes の矛盾へ接続します。

## 局所表示と大域化

[余接束](lean/CotangentFiber.lean) を各座標で複素線形汎関数の空間と同定し、[外微分と制限の式](lean/ProductFormRead.lean) を導きます。[誘導計量](lean/InducedMetric.lean) が Kähler であることは任意の正則はめ込みについて証明しています。

[束値形式の座標被覆](lean/FrameCoordinates.lean) と [捩った Dolbeault 作用素](lean/LocalOperatorsFromForms.lean) を構成し、[AdaptedEstimate](lean/AdaptedEstimate.lean) で評価に代入します。主記号の完全性、三つの局所積分の式、外積の行列表示はこの段階で証明済みです。

## 固定するデータ

[適合座標とイデアル枠](lean/ProductCover.lean)、[内側の被覆と延長領域](lean/ProductExtension.lean)、底の非空な凸座標像、共通半径の積領域、[一次の座標変換式](lean/FirstOrderCoordinates.lean) を用います。法束の正の冪に関する非延長条件は命題の仮定です。閉埋め込みだけを入力にして、これらの局所データを一括して選ぶ定理は含みません。

元の被覆を保つ場合は、合併上連続で $Y$ 上恒等となる写像を使います。[proposition_4_1_tube](lean/Proposition41Bundles.lean) では、底の被覆を保って法方向の半径だけを一度縮め、計量から作った管近傍の射影を用います。

## 検証

[再検証の手順](README.md#reproducing-the-checks) に従ってください。公理検査では証明に用いた公理を調べます。定理の引数に残っている幾何的な仮定は、各定理の型で確認できます。
