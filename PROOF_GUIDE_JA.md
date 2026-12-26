# 各節の証明と仮定

[日本語の案内](FORMALIZATION_INDEX_JA.md) · [英語の対応表](MANUSCRIPT_MAPPING.md) · [arXiv:2612.34962v1](https://arxiv.org/abs/2612.34962v1)

[命題3.1](lean/CanonicalReduction.lean) は標準切断で述べた系1.2を仮定します。[途中の帰着](lean/Proposition31Complete.lean) では任意の横断的な定義切断を用いますが、同じイデアルの生成元に合わせて枠を選ぶと、二つの表示で各次数の解を共有できます。[Inspect.lean](Inspect.lean) で実際の系1.2の型がこの仮定に合うことを検査できます。この型の照合は証明が済んだ後に行います。

[定理1.1](lean/CINormalFormula.lean) と [系1.2](lean/Corollary12.lean) の証明はともに [§4 の `non_torsion_extension`](lean/CLPTExtension.lean#L68-L76) を使います。定理1.1では [`main_linearization_inside`](lean/MainLinearization.lean#L40-L47) から [`linearization_of_nontorsion_extension`](lean/NonTorsionExtension.lean#L61-L75) を通じて命題3.1の仮定を満たします。系1.2では同じ延長結果から得た `hypersurface_assertion` を標準切断に適用します。一方の最終定理を他方の証明に読み込む箇所はありません。

原稿の手順と異なる箇所もあります。§3の正則方向の存在には Baire のカテゴリーの議論を用います。命題4.1の反証法では、Montel の定理で部分列を取る箇所を、[正規化](lean/GeneralCounter.lean) と [小さいパラメータの評価](lean/DirectLimit.lean)、[位相を合わせた後の振動の評価](lean/OscillationLimit.lean) で処理し、[Stokes の矛盾](lean/CompactStokes.lean) につなげます。

番号付きの結果を単独で確認できるようにした宣言もあります。例えば系1.3の証明は、補題5.2と命題5.3をまとめた宣言を直接呼ぶ代わりに、その証明の基になる帰納法を使います。引用結果については、del Pezzo 多様体の全次元での存在・分類など、ここで用いない主張は対象外です。

## 主定理

[main_linearization](lean/MainLinearization.lean) は同じ直線束の大域切断の共通零点集合 $Y$ を扱います。[IsTransverse](lean/CITransverse.lean) が $Y$ 上での消滅と微分の全射性を、[NoOtherZeros](lean/SliceZero.lean) が逆の包含を表します。$Y$ の次元を $q+1$、切断の本数を $r+1$ とし、[main_linearization_of_transverse](lean/CINormalFormula.lean) では $X$ の次元を独立に与えます。[横断性から余次元を導き](lean/CINormalDimension.lean)、切断の微分の[核と像](lean/CINormalExact.lean)を計算して、接束の商である法束を制限線束の直和と正則に同定します。

各次数で異なる被覆を許す [InfiniteType](lean/CIFrames.lean) と $L|_Y$ のユニタリ平坦性から、ある開近傍 $V$ 上で $L|_V$ がユニタリ平坦になることを [ANNS 定義2.123](lean/LinearFrameANNS.lean) の意味で証明します。指定された開近傍の中に $V$ を取る版が `main_linearization_inside` です。命題3.1に渡す [超曲面版](lean/LinearHypersurface.lean) は無限型を記述するために横断的な定義切断を使います。スライスへの適用時には証明内でこの切断を用意します。

**系1.2**　[corollary_1_2](lean/Corollary12.lean) は閉埋め込みから因子束の標準切断を構成し、共通零点の一致と横断性を証明します。無限型をこの切断で記述できるので、定義切断を別に与える必要はありません。

## 例2.1と定義2.3

[例2.1](lean/DPExample21.lean) では、原稿のとおり、平面の相異なる8点をブローアップした次数1の del Pezzo 曲面を出発点とします。偏極が反標準束であることと、[滑らかで連結な反標準曲線](lean/DPExampleCurve.lean) の存在を示します。曲線上の点 $q$ が8本の例外曲線の外にあるとき、さらに $q$ をブローアップした曲面は [平面の相異なる9点のブローアップ](lean/DPExampleCenters.lean) であり、補正後の線束は反標準束です。当初の曲面が del Pezzo であることは仮定に含めています。

[定義2.3](lean/CIFiniteType.lean) では、横断性と制限線束の平坦性から1次の系を作ります。ある次数の系はより低い次数でも使えるので、有限型のときは系が存在する最大の正整数が一意に決まります。次の次数の系が存在しないという条件は、被覆間の移送により固定した積座標でも判定できます。[序論の曲線の場合](lean/CurveClasses.lean) には、コンパクト Kähler 曲面内で法束がユニタリ平坦な滑らかな曲線について、系1.2からクラス $\gamma$ が生じないことを導きます。

## §2.2　ユニタリ平坦線束の局所表示

[補題2.2](lean/Lemma22.lean) は線束の類の空間では自明束の近傍を、正則1形式の空間では零元の近傍を先に固定します。原稿が引用する Albanese 写像による引き戻しの箇所には、[ANNS III.2.138 の周期格子による商](lean/FlatParameterPicard.lean)と [Hodge 同型](lean/KahlerOne.lean)を用いました。正則1形式は固定計量の積分ノルムを持つ `KahlerOne.Space` で表し、`holomorphic` で正則余接切断と同定します。

[与えた線束](lean/FlatPotentialClass.lean) の[局所平行単位枠](lean/FlatParallelFrames.lean) に関する係数を貼り合わせ、一つの大域的な滑らかな単位枠を得ます。この枠での[接続と Dolbeault 作用素の式](lean/FlatGaugeOperators.lean) を任意次数の形式について示します。逆に、[接続の式を満たす任意の滑らかな単位枠](lean/FlatArbitraryFrame.lean) の係数から[局所的に実数値の偏角](lean/FlatUnitLog.lean) を取り、枠を変えても小さい正則1形式が一意であることを示します。[逆写像の連続性](lean/FlatSmallParameters.lean) から列全体の $L^2$ 収束と、十分大きい添字での非自明性の判定が従います。[零次元](lean/FlatParameterPoint.lean) も含みます。

## §2.3 の被覆の選び方

超曲面の場合の [coordinates_2_3](lean/Coordinates23.lean) には非延長条件が不要です。

1. [余法束の平坦性](lean/FlatIdeal.lean) から出発し、[正則単元の持ち上げ](lean/FlatIdealUnit.lean) で周囲のイデアルの生成元を調整します。[FlatIdealConormal](lean/FlatIdealConormal.lean) で $dw_j|_Y$ を法束の双対の正則局所枠と同定します。
2. [周囲の正則座標](lean/AmbientIdeal.lean) の最後の座標をこの生成元に指定し、[底の座標](lean/AxisIdeal.lean) を残りの成分から得ます。[IdealWindow](lean/IdealWindow.lean) は両方の座標が有効な範囲に閉球が入るようにします。
3. [IdealSelection](lean/IdealSelection.lean) は半径を半分にした内側の球で有限部分被覆を選びます。[IdealProductClosure](lean/IdealProductClosure.lean) では共通半径の積領域の閉包が延長領域に入ることと、延長した枠の定義関数がそこで最後の座標に一致することを確認できます。
4. [IdealAmbientPhase](lean/IdealAmbientPhase.lean) で重なり全体に局所定数の位相と正則な補正項を作ります。[AxisIdealOrder](lean/AxisIdealOrder.lean) が二次の遷移式を与えます。[AxisIdealDiscs](lean/AxisIdealDiscs.lean) では $U_j\cap U_k^*$ 上で共通の閉円板を取り、$|w_k|\geq |w_j|/2$ を証明します。

## §2.4　Ueda 類と一段の補正

$\mu=m+1$ と書きます。$t_{jk}w_k-w_j$ の $\mu+1$ 次の[係数](lean/UedaLeadingTerm.lean) から[コサイクル条件](lean/UedaCocycleClass.lean) を導きます。接束の商から得た[余法枠](lean/UedaConormalFrame.lean) で $f_{jk,\mu+1}(dw_j|_Y)^{\otimes\mu}$ を表し、ANNS の Čech 比較写像により、与えた系の [Ueda 類](lean/HypersurfaceUedaClass.lean) を $H^1(Y,N_{Y/X}^{-\mu})$ に定めます。

$1/(\mu w_j^\mu)$ の差が定める類は [この類の負](lean/UedaInverseClass.lean) です。したがって補正方程式の符号は $t_{jk}^{-\mu}F_k-F_j=f_{jk,\mu+1}$ となります。類の消滅は、$w_j=u_j+F_j u_j^{\mu+1}$ という[一段の補正](lean/UedaSingleCorrection.lean) によって型を一つ上げ、逆冪を定数項まで貼り合わせられることと同値です。比較の対象は与えた系であり、任意の系の取り替えに対する不変性はこの定理には含めていません。

## 補題2.4　大域切断から積座標を構成し、無限型を移送する

補題2.4 の入口は [lemma_2_4_ambient](lean/Lemma24Ambient.lean) です。コンパクト Hausdorff な複素多様体 $X$ への連結な $Y$ の閉埋め込み、可逆層 $L$ とその $r$ 本の大域切断、$L|_Y$ のユニタリ平坦性を与えます。$r>0$ は任意です。$Y$ 上で全切断が消え、微分が階数 $r$ をもつことを [IsTransverse](lean/CITransverse.lean) としました。近傍での主張なので、$Y$ から離れた共通零点の有無は問いません。形式補正係数の一意存在には、さらに $L|_Y$ の非捩れ性と $(Y,X)$ の無限型を仮定します。

| 原稿の段階 | Lean での構成 |
| --- | --- |
| §2.3 の枠と座標 | [平坦枠に合わせた局所枠](lean/CILine.lean) を選び、[積座標](lean/CIProduct.lean) の最後の $r$ 成分を同じ枠での切断の表示に取ります。[共通の比](lean/CICommonRatio.lean) は成分で割らず、ベクトルの等式として示します。 |
| 被覆の選択 | [三重に入れ子にした有限被覆](lean/CIProductSelection.lean) と共通半径を選び、[開集合の像と閉包の包含](lean/CIProductDomains.lean) を示します。有限部分被覆と共通半径の同時選択には、ANNS に収録された [CompactWidths](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/UedaTypeLinearization/LocalExtension/CompactWidths.lean) を使います。 |
| 無限型 | [HasType と InfiniteType](lean/CIFrames.lean) では次数ごとに被覆・枠・定義関数を選べます。全微分は [許容座標に依存せず](lean/CINormalized.lean)、遷移差の次数は [定義イデアルの茎の冪](lean/CIOverlapVanishing.lean) で判定します。 |
| 被覆間の移送 | [異なる平坦枠の比の局所定数性](lean/CILineRigidity.lean) を使い、[有限次数の係数を貼り合わせます](lean/JetTransportGlue.lean)。[ambient_transfer](lean/CIAmbientTransfer.lean) では新旧パッチの重なりすべてでジェットが一致します。[infinite_iff](lean/CITransport.lean) により、無限型を任意の適合積被覆で検査できます。 |
| 一意性と延長 | [制限直線束の非捩れ性](lean/CIFormal.lean) から一意性を導きます。[Equations](lean/CIEquations.lean) は原稿にある片側の打ち切り方程式です。[Solutions](lean/CISelectedJets.lean) は実際に選んだ積領域内で開近傍と逆関数を与えます。全次数の係数は共通の大きい被覆へ延長されます。 |

## 固定積座標で形式補正係数を作る

[lemma_2_4_ideal_extended](lean/Lemma24Ideal.lean) は、任意の正の余次元で、共通のスカラー遷移をもつ固定積座標を扱います。コンパクト連結な $Y$ の被覆、$L|_Y$ を表すユニタリな Čech コサイクル、その非捩れ性、[正則な座標変換と法方向の一次項](lean/JetVectorChartsData.lean) と無限型の条件を与えます。座標変換の基底成分は法変数に依存して構いません。

1. [IdealInfinite](lean/JetVectorIdeal.lean) は各 $m\ge0$ に対して型 $m+1$ の系が存在するという条件です。各次数の系は独立に選びます。積座標の正則関数の芽について、[法座標のイデアルの $d$ 乗と $O(\lVert w\rVert^d)$ の同値性](lean/JetIdealPower.lean) を証明しています。
2. 二つの系が次数 $\mu-1$ まで一致するとき、[次数 $\mu$ の差の変換則](lean/JetVectorForward.lean) を示します。差の各成分は $(L|_Y)^{1-\mu}$ の大域切断を与え、[ANNS の消滅定理](lean/JetVanish.lean) により零です。
3. [select_coefficients](lean/JetVectorSelection.lean) は型 $\mu$ の系の局所逆関数から $F_{j,\mu}$ を取り出します。任意のより高い型の系でも同じ係数を得るので、一つの係数族が全次数を同時に満たします。ベクトル版の添字 $d$ は次数 $d+2$ です。
4. [OpenStage](lean/Lemma24Vector.lean) は次数 $m+1$ までの打ち切りに対し、開近傍で両側の逆関数の等式を与えます。[IdealStages](lean/JetVectorIdeal.lean) は遷移差と、任意の型 $m+1$ 以上の系との差がともに $\mathcal I_Y^{m+2}$ に成分ごとに入ることを表します。$m=0$ では $u_j^{[0]}=w_j$ です。
5. 大きい被覆で無限型を仮定し、各閉包が元のパッチに入る被覆に制限して正則延長を得ます。一意性は小さい被覆だけで定義された解にも及びます。

超曲面の場合は [lemma_2_4_hypersurface](lean/Lemma24.lean) が閉埋め込みの定義イデアルの茎と幾何的な法束を使います。[section_4_from_infinite_type](lean/Section4InfiniteType.lean) は、§4 の仮定から選んだ被覆で無限型を仮定すると、係数の一意存在、共通半径での収束、厳密な貼り合わせ、[全有限ジェットとの一致](lean/JetRealization.lean) をまとめて与えます。この §4 の定理は超曲面用の型の条件を選択済みの被覆で受け取ります。大域切断から作る被覆間の比較は [CITransport](lean/CITransport.lean) にあります。

## §3　高余次元から超曲面へ

[section_3_slices](lean/Section3Slices.lean) で結論をまとめています。Lean では $\dim Y=q+1$、切断の本数は $r+1$、第1成分の添字は $0$ です。補題2.4の積座標と形式逆変換を一度選び、その後で方向 $v\in\mathbb C^r$ を動かします。

1. [補題3.2](lean/SliceCompact.lean) では、局所枠によらない方程式で $\widehat S_v$ を定め、$Y$ を含む連結成分を取ります。全方向で $Y$ に沿う正則性が成り立ちます。外側での例外方向は比写像の臨界値です。[臨界値集合が第一類であること](lean/SliceLocusSard.lean) とコンパクト性から、正則方向全体が開稠密になります。測度零はこの証明では扱いません。
2. [横断円板](lean/SliceDisk.lean) 上で切断の値は $t(1,v)$ です。第一成分の単純零点性と大域的な共通零点の仮定から、[因子と法束の同型](lean/SliceNormal.lean) を得ます。[引き戻した計量](lean/SliceAtlasMetric.lean) は Kähler で、さらに $Y$ に制限した計量も一致します。
3. [無限型の移送](lean/SliceInfinite.lean) では、切断の一次微分と重なりの誤差が属するイデアルの冪を引き戻します。[補題2.5の共通因子](lean/SliceRadialFactor.lean) により、補題2.4の各有限打ち切りの逆関数もスライスを保ちます。[元の基底座標を保つ積被覆](lean/SliceLocusProductsCover.lean) で、[一変数の逆変換の係数](lean/SliceIdentification.lean) が $F^1_{j,\mu}(z;(1,v))$ と一致します。
4. [補題3.3](lean/Lemma33.lean) では、共通因子をもつ級数が空でない開集合に属する各方向で収束すると仮定します。方向ごとの収束半径が異なっても、もとの法変数の共通多重円板で、共通因子とベクトル級数の[正規収束](lean/SliceConvergence.lean) が得られます。評価は内側の被覆の各開集合の閉包上で一様です。

### 命題3.1 の線形化

[非捩れの場合の定理](lean/Section3Linearization.lean) は、原稿どおり超曲面版の系を仮定します。任意に指定した $Y$ の近傍 $T$ に対して $Y\subset V\subset T$ となる開集合 $V$ を取り、$L|_V$ が ANNS 定義2.123 の意味でユニタリ平坦になることを示します。

1. [各スライスで超曲面版を適用](lean/LinearHypersurface.lean) し、[一次微分を指定した定義関数](lean/LinearFrameExact.lean) を作ります。基点を固定して逆変換を展開すると、[一変数の収束条件](lean/LinearScalarFlat.lean) が得られます。係数は一意性から元の多変数係数を制限したものに一致します。
2. [収束した級数と共通因子](lean/LinearSeries.lean) から [局所逆](lean/LinearInverse.lean) を構成します。基点も動かして両側の逆写像の等式を示し、[すべての打ち切りの逆変換と比較](lean/LinearInverseJets.lean) します。遷移式の差がイデアルの全冪に入るので、[局所環での分離性](lean/LinearSeparation.lean) から芽が一致します。
3. [ANNS に収録された有限被覆の縮小定理を適用](lean/LinearRealize.lean) して、すべての重なりで同時に式を成立させます。$w_j=\lambda_j u_j$ の単元で [枠を取り直す](lean/LinearGluing.lean) と、大域切断の成分が $u_j$ となります。$Y$ 上では $\lambda_j=1$、外では少なくとも一成分が零でないことから遷移係数の絶対値は 1 です。

### §2 の有限位数の場合と命題3.1の結論

中間定理 [proposition_3_1_complete](lean/Proposition31Complete.lean) は任意の横断的な定義切断を使う超曲面版を仮定します。[命題3.1](lean/CanonicalReduction.lean) では標準切断を使う系1.2からこの仮定を導きます。有限位数の場合に必要な `TorsionDivisorInput` は `torsion_divisor_input` で証明します。ここで扱う [K2 定理1.1(ii)](https://arxiv.org/pdf/1606.01837) の範囲は、同じ直線束の切断が定める完全交叉で、制限直線束が有限位数の場合です。

1. [有限次の解を低次から揃え](lean/K2Align.lean)、次数 $n\ge 2$ で $(L|_Y)^{1-n}$ が自明なときは、固定した一つの局所枠の一点で逆変換の $n$ 次係数を零にします。[平行な補正](lean/K2Pivot.lean) は [低次の係数を変えません](lean/K2AlignShift.lean)。この操作を繰り返して [一つの形式解](lean/K2Formal.lean) を作り、[各斉次項が法変数のスカラー倍](lean/K2Radial.lean) になることを示します。
2. [ANNS の Čech 評価](lean/K2EstimateOrbit.lean) では、自明な冪で一点正規化を使います。他の冪の類は有限個なので、零からの距離に共通の正の下界があります。[内側の被覆との重なり](lean/K2Estimate.lean) での誤差から、固定した束について次数によらない評価が得られます。
3. [法方向の直線上の式](lean/K2Ray.lean) で、基点の移動による $n$ 次係数の変化は $n+1$ 次以上です。[ANNS に収録された Cauchy 評価](lean/K2Taylor.lean) を使い、[低次の係数だけで誤差を評価](lean/K2Compose.lean) します。[優級数](lean/K2Majorant.lean) で [各方向の指数評価](lean/K2Growth.lean) を得てから、[多変数の共通評価](lean/K2Directions.lean) に戻します。
4. [torsion_realization](lean/K2Torsion.lean) は収束した逆級数と実際の局所逆、その貼り合わせを与えます。第1成分を取り出せば §2 の局所方程式が得られ、[元の束への移行](lean/LinearFirstDivisor.lean) に使えます。直接の結論 `linearization_finite_order` は余次元1と位数1も含みます。

### §4 からの接続

[非延長の場合の超曲面版](lean/LinearSectionFour.lean) は、正の法束冪が周囲の空間上のユニタリ平坦線束の制限と同型にならないと仮定します。[枠と生成元の対応](lean/LinearMatched.lean) から、次数ごとに異なる被覆を許した無限型を [§4 の積被覆に移し](lean/LinearProduct.lean)、補正後の定義関数から [因子束の近傍平坦性](lean/LinearDivisor.lean) を導きます。さらに、[法束が有限位数の超曲面版](lean/K2Hypersurface.lean) が得られます。[中間定理](lean/NonTorsionExtension.lean) の仮定 `NonTorsionExtensionAssertion` は[non_torsion_extension](lean/CLPTExtension.lean) で証明済みです。

## 非捩れの法束の正の冪が延長する場合

§4 冒頭で引用される [CLPT 定理4.4](https://arxiv.org/pdf/1512.06623#page=16) のうち、ここで必要な近傍平坦性を [non_torsion_extension](lean/CLPTExtension.lean) として証明します。

1. [補題4.3](lean/CLPTIdeal.lean) の消滅から [Green 分解](lean/CLPTGreen.lean) によって、[十分小さい摂動での完全性](lean/CLPTSolvable.lean) を得ます。
2. [双対枠](lean/CLPTBundle.lean) と [実ポテンシャルの指数関数](lean/CLPTAtlas.lean) を使います。[大域形式の同値](lean/CLPTInverse.lean) が [微分と両立](lean/CLPTComparison.lean) することを示し、Serre 双対から小さい平坦な捩り $F$ について $H^1(X,F\otimes\mathcal I_Y)=0$ を得ます。
3. [与えられた延長線束の双対の正のテンソル冪](lean/CLPTSmallExtension.lean) を使い、この消滅が成立し、$F|_Y\cong N_{Y/X}^{-m}$ となる $m>0$ と $F$ を選びます。[無限型から取った有限次の系](lean/CLPTVanishing.lean) で [分子の差の消滅次数](lean/CLPTOverlap.lean) を確認します。
4. [切断の持ち上げ](lean/CLPTLiftDivisor.lean) により $F\otimes[mY]$ の $Y$ 上で消えない大域切断を得ます。ANNS に収録された [局所冪根](lean/CLPTRoot.lean) を適用して $[Y]$ のユニタリ平坦な枠を構成します。

この証明が扱うのは主定理で使う帰結です。命題4.1には原稿どおり非延長の仮定があります。

## 命題4.1の仮定と結論

§4.2 Step 1 の [Green 作用素](lean/TwistedGreen.lean) は補題4.3から零点での単射性を得て構成します。全次数に共通の近傍で滑らかな形式上の同一の逆作用素が各 Sobolev 逆作用素に一致し、各 $k\ge 0$ で $H^k$ から $H^{k+2}$ への[作用素ノルムで実 $C^\infty$ に依存](lean/TwistedGreenDependence.lean) します。

[proposition_4_1_intrinsic](lean/Proposition41Intrinsic.lean) は、正の次元の連結な滑らかな超曲面の閉埋め込み、連結コンパクトな周囲の多様体の Kähler 計量、法束のユニタリ平坦性、正のテンソル冪の非延長条件から始めます。§2.3 の局所データを選び、この被覆で命題4.1の評価を証明します。定数を選ぶ順序は [BundleEstimate](lean/Proposition41Bundles.lean) で確認できます。

[KT3.LaurentFamily.proposition_4_1_geometric](lean/Proposition41Geometric.lean) は §2.3 の積座標被覆と近傍からの連続なレトラクションなどを固定し、法束の平坦性、係数線束の平坦延長と局所枠の存在、一様評価をまとめて与えます。任意の $\rho_0>0$ に対して $C>0$ と $0<\rho\leq\rho_0$ を選び、$\rho$ を積座標の半径より小さくできます。

$$
\|h\|_{\mathcal U}\le C\,\|P\|_{\mathcal U\times S^1_\rho}.
$$

定数を選んだ後で、任意の非自明なユニタリ平坦線束 $E$、その平坦延長と平行単位枠、正の極次数 $\nu$、[局所切断](lean/ProductPoleSections.lean) を取ります。重なりで $\tau_{jk}q_k-q_j=O(w_j)$ を仮定します。[ProductPoleOverlap](lean/ProductPoleOverlap.lean) は、これがテンソル積の枠で比較した正則な分子の差が $\nu+1$ 次以上で消えることと同値だと示します。

[上限の定義](lean/ProductSupremum.lean) は開集合上で最大値の存在を要求しません。無限大を許す上限で不等式を証明し、右辺の主部のノルムが有限なら、左辺も有限で通常の実数として不等式が成り立つことを示します。

## 命題4.1を各次数に適用する

§4.1 の[主部の差](lean/PrincipalCorrectionGamma.lean) は重なりで正則に延長できると仮定し、その制限から障害類を構成します。非自明なユニタリ平坦線束では、この類の消滅と命題4.1の評価から[重なりの方程式を満たす補正族の一意性と各開集合での上界](lean/PrincipalCorrectionEstimate.lean) が従います。円周上で主部が $M$ 以下なら、補正は $CM$ 以下です。

[section_4_1_intrinsic](lean/Section41Intrinsic.lean) が §4.1 と §4.3 の接続点です。被覆と遷移関数を選び、命題4.1 の定数 $C,\rho$ と補正級数の収束半径 $r>0$ を固定してから、係数族を与えます。すでに被覆がある場合は [section_4_1_fixed](lean/Section41Fixed.lean) が使えます。

1. [FiniteSystem](lean/CorrectionStages.lean) は、補題2.4 のうちここで使う条件です。正の添字 $m$ は $F_{j,m+1}$ に対応し、各打ち切りの逆関数は $t_{jk}u_k^{[m]}-u_j^{[m]}=O(w_j^{m+2})$ を満たします。定義域は次数ごとに変わって構いません。[形式補正の構成](lean/Lemma24.lean) からこの条件が従います。
2. [CorrectionPower](lean/CorrectionPower.lean) は、非自明な $N_{Y/X}^{-m}$ の延長と有限 Laurent 多項式に対応する切断を構成し、命題4.1 を適用します。半径 $\rho$ の円上で評価するのは有限主部です。
3. [CorrectionBounds](lean/CorrectionBounds.lean) は $M_1,M_2$、分母 $1/\ell,1/k$ を残した漸化不等式、$M_m\le B_m$ と指数上界をまとめます。[CommonDisk](lean/CorrectionBoundsDisk.lean) は全パッチの全基点と $\lvert u\rvert\le r$ にわたる一様収束、および絶対値の和の上界 $\lvert u\rvert B(\lvert u\rvert)$ を与えます。
4. [DefiningSystem](lean/CorrectionDefining.lean) は、内側の被覆を保って縮めた一つの開被覆上で、逆関数の方程式と $t_{jk}u_k=u_j$ を与えます。$w_j/u_j$ は $Y$ 上で値1の正則な単元になり、$Y$ の外で $1/u_k=t_{jk}/u_j$ が成り立ちます。

## 線束から局所表示へ

[IntrinsicNormal](lean/IntrinsicNormal.lean) は $T_X|_Y/T_Y$ を正則線束として構成し、イデアル線束の双対の制限と同定します。[IntrinsicNormalParallel](lean/IntrinsicNormalParallel.lean) は $dw_j$ で定まる局所枠の変換則を示します。[NormalCharacter](lean/NormalCharacter.lean) はこの法束の類を同定し、正のテンソル冪が平坦線束の制限と同型にならない条件を Čech 類の条件と両方向に結びます。

[FlatLineExtension](lean/FlatLineExtension.lean) では、管近傍の連続な射影で局所定数層の類を引き戻し、その類から正則平坦線束を作ります。[FlatUnion](lean/FlatUnion.lean) が制限の同型を確認し、[ProductFlatLift](lean/ProductFlatLift.lean) が各積領域で平行枠を与えます。[ProductPoleFrame](lean/ProductPoleFrame.lean) は $\widetilde E\otimes (\mathcal I_Y^\vee)^{\otimes\nu}$ の局所切断と正則な分子の間の全単射です。

## 証明の読み順

1. [ProductNumerator](lean/ProductNumerator.lean) で正則な分子から係数と正次数の余りを得ます。[ProductDisc](lean/ProductDisc.lean) と [ProductExtension](lean/ProductExtension.lean) で座標変換を法方向に制限し、[ProductFamily](lean/ProductFamily.lean) で全データに共通の半径を選びます。
2. [LaurentDivide](lean/LaurentDivide.lean) は多変数の Riemann の除去可能特異点定理を適用します。[DivisorGerm](lean/DivisorGerm.lean) で、差商の正則延長、定義方程式の比、最後の座標を指定した積座標を管近傍の議論に渡します。
3. [SobolevForms](lean/SobolevForms.lean) は ANNS の滑らかな切断と束値形式を連続線形同型で同定します。[SobolevMatchMetric](lean/SobolevMatchMetric.lean) と [SobolevMatchFrames](lean/SobolevMatchFrames.lean) で計量と体積密度を構成し、積分内積の一致を証明します。[SobolevFormsOperators](lean/SobolevFormsOperators.lean) では局所試験形式の零延長と台の保存を使います。
4. [ProductEstimate](lean/ProductEstimate.lean) から [NativeGermEstimate](lean/NativeGermEstimate.lean) へ進みます。[分子のコンパクト集合上一様な収束](lean/PoleCompactLimit.lean) には、形式の Fréchet 空間での収束、各点での評価の連続性と閉グラフ定理を使います。[HorizontalEstimate](lean/HorizontalEstimate.lean) から[局所積分の極限](lean/RawLimits.lean) を [CompactStokes](lean/CompactStokes.lean) に渡します。十分小さい各半径で境界積分が零になることと、留数による極限とを比較して矛盾を得ます。

## 局所表示と大域化

[余接束](lean/CotangentFiber.lean) を各座標で複素線形汎関数の空間と同定し、[外微分と制限の式](lean/ProductFormRead.lean) を導きます。[誘導計量](lean/InducedMetric.lean) が Kähler であることは任意の正則はめ込みについて証明しています。

[束値形式の座標被覆](lean/FrameCoordinates.lean) と [捩った Dolbeault 作用素](lean/LocalOperatorsFromForms.lean) を構成し、[AdaptedEstimate](lean/AdaptedEstimate.lean) で評価に代入します。主記号の完全性、三つの局所積分の式、外積の行列表示はこの段階で証明済みです。

## 定理の使い分け

[固定被覆版](lean/Proposition41Geometric.lean) は §2.3 に従って既に選んだ被覆に使えます。[被覆を選ぶ版](lean/Proposition41Intrinsic.lean) では、積領域の半径 $\rho_*$ が `D.R`、重なりの閉円板の半径が $R$ です。$0<\rho_0<\min(R,R/2)$ を確保します。指定した開近傍内に各積領域の閉包まで入れたい場合には `proposition_4_1_within` を使えます。

命題4.1 用の局所データは余次元1の場合を扱います。一般の正の余次元で複数の切断に共通の枠を選び、積座標を構成する定理は [KT3.CI.coordinates_2_3](lean/Lemma24CompleteIntersection.lean) です。

## §5　半正値性と del Pezzo 多様体への応用

[狭義変換の旗](lean/DPFlagSequence.lean) の各段で、乗法と制限からなる短完全列を任意の整数冪について構成します。正の冪では帰納法で用いる写像と一致します。

**系5.1**　[main_semipositive](lean/MainSemipositive.lean) は主定理と同じ仮定から、元の可逆層を表す正則線束と滑らかな Hermitian 計量を構成する。[曲率の条件](lean/SemiFromFlat.lean) は、各点で Chern 曲率行列が半正値であり、共通零集合の開近傍ではゼロになるというもの。線束の表示をあらかじめ指定する場合は[semipositive_in](lean/MainSemipositive.lean#L40) を使う。

切断の成分を $f^\lambda$ とすると、零点の外では重み $\log\sum_\lambda |f^\lambda|^2$ の [Levi 形式](lean/SemiBergman.lean) を計算できる。平坦枠の下で [定数との正則化最大](lean/SemiCutoff.lean) を取り、[境界付近の一様下界](lean/SemiCollar.lean) から [重みを貼り合わせる](lean/SemiPaste.lean)。[得られた計量](lean/SemiMetric.lean) の [局所曲率](lean/SemiLocal.lean) を両領域で調べる。

**補題5.2・命題5.3**　[lemma_5_2 と proposition_5_3](lean/DPFlagResults.lean) は、捩れの位数 $\ell$ を Picard 群の元の位数で表す。補題の消滅範囲は整数 $0\le a<\ell$ である。$a=0$ では [Kodaira 消滅](lean/DPFlagKodaira.lean)、[一点を越える正則1形式の延長](lean/DPDescent.lean)、[Hodge 対称性](lean/DPHodge.lean) によって [ブローアップの前後で両群の消滅](lean/DPModification.lean) を示す。正の指数では [切断から短完全列を作り](lean/DPFlagStep.lean)、[二重帰納](lean/DPFlag.lean) で $a<\ell$ の消滅を証明する。命題では $\ell$ 乗の大域生成を示し、持ち上げた切断の[局所冪根](lean/DPFlagRoots.lean) を使って遷移関数の $\ell$ 乗が1となる枠を構成する。これにより近傍平坦性と無限型を得る。

**系1.3**　[corollary_1_3_complete](lean/Corollary13Complete.lean) は偏極の仮定から一般の元を選び、交叉曲線上の各点でブローアップの座標を選んで反標準束の半正値性を示す。[corollary_1_3_of_curve](lean/Corollary13Curve.lean) は元の偏極 $(V_0,F)$ と、原稿の系で与えられた横断的交叉曲線 $C$ を使う。$C$ 上の任意の点でブローアップした空間の反標準束に、各点で Chern 曲率が半正値になる滑らかな Hermitian 計量を構成する。次元は $n=r+2$、切断は $r+1$ 本。全切断の共通零集合上でのみ微分の全射性を仮定し、[可逆な一次変換](lean/DPBertiniReselect.lean) で曲線を保ったまま中間の交叉も横断的にする。各段の [非空性と連結性](lean/DPConnectFlag.lean) は Kodaira 消滅と Serre 双対から導く。

**§2.1 の一般の元の選択**　[corollary_1_3_of_numbers](lean/Corollary13Complete.lean) では、全次元 $n\ge2$ で $|F|^{n-1}$ の空でない開稠密集合を複素位相で選ぶ。[Kuznetsov–Prokhorov 命題2.2(ii)](https://www.mathnet.ru/php/archive.phtml?jrnid=im&option_lang=eng&paperid=9385&wshow=paper) のうち、滑らかな次数1の場合に使う [基点の一意性と各基本因子のそこでの滑らかさ](lean/DPTAll.lean) を偏極の仮定から導く。

- 全次元で [切断空間の次元は $n$](lean/DPKPNumbers.lean) であり、[基点が存在する](lean/DPKPBase.lean)。原稿どおり曲線 $C$ が既に与えられた場合は、[point_of_curve](lean/DPKPBase.lean) が一意性と滑らかさも与える。
- [有効因子への分解の排除](lean/DPKPFactor.lean) と [局所商の貼り合わせ](lean/DPKPCoprime.lean) から、第2切断までの乗法の単射性が従う。曲面ではこれで切断環の商が高次数で1次元と分かる。[二点での値](lean/DPKPTwoPoints.lean) と [一点での値と方向微分](lean/DPKPTestJet.lean) の補間により、二つの基点も共通の非零接方向も生じない。
- [三次元](lean/DPTThreefold.lean) では最初の二切断で割った商の次元は高次数で一段ごとに1ずつ増える。[補助切断を二つ使った評価](lean/DPTKernel.lean) から第3切断による乗法の核が零と分かる。
- [全次元の単射性](lean/DPTAll.lean) は任意の順序付き基底について、次数0を含むすべての次数で成り立つ。[高い冪の滑らかな旗](lean/DPTFlagChain.lean) と [切断の割り切れ方](lean/DPTViewDivision.lean) から補助正則列を構成する。基本切断を一つ加えるたびに [残る正則列の長さ](lean/DPTChain.lean) と [差分の階数](lean/DPTChainStep.lean) を一つ下げる。
- 商の中の非零斉次イデアルには、次元の [最高階差分が正の整数になる](lean/DPTSizePositive.lean) ことを示した。乗法の核と像についてこの和が1になり、[像が非零なので核は零](lean/DPTUnit.lean)。これで [LaterCuts](lean/DPKPSurface.lean) が要求する単射性も従う。証明の流れは [原稿対応表](MANUSCRIPT_MAPPING.md#geometric-inputs-to-the-del-pezzo-application) に記した。

切る順の逆に切断を並べ、[各段への制限の横断性](lean/DPLowerJacobianRank.lean) と [元の旗](lean/DPLowerSelected.lean) を構成し、[最高自己交叉数](lean/DPDegreeTop.lean) を [順に制限して曲線の次数](lean/DPSelectedNumber.lean) を求める。

[例外因子の局所方程式で割った成分の貼り合わせ](lean/DPDivideExact.lean) により、$L=\pi^*F\otimes[-E]$ の大域切断を一意に得る。[各切断の零集合と狭義変換の一致](lean/DPChosenTransforms.lean)、[共通零集合と横断性](lean/DPGlobalSections.lean)、[曲線上での点による捩り](lean/DPLiftCurveAny.lean)、[上の旗](lean/DPCommutingFlag.lean)、[Kähler 計量](lean/DPKahler.lean) を証明の中で用意する。[元の切断を使う証明](lean/DPOriginalTuple.lean) から [捩れと非捩れの場合の議論](lean/DelPezzoTransforms.lean) に進み、[反標準束に計量を移す](lean/SemiTensor.lean)。
