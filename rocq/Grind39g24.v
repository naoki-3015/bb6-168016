(* ================================================================= *)
(* Phase 71: CASCADE71 segments CASCADE71ah. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind39e38 Grind39e39 Grind39e40 Grind39e42 Grind39e43 Grind39e44 Grind39e46 Grind39e47 Grind39e48 Grind39e49 Grind39m7 Grind39m8 Grind39m9 Grind39g23.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE71ah : forall w,
  hsteps (HB [27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 221248228 1 420067289 ((226818869, 2) :: (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)
         (HB [221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 420067288 1 226818868 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1).
Proof.
  intro w.
  (* step 749: sTUP *)
  apply (hsteps_trans _ (HC [27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 221248228 420067288 2 ((226818867, 2) :: (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    rewrite NUM71X143.
    rewrite NUM71X144.
    apply (sTUP [27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 221248228 420067289 226818869 2 ((1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); closearith.
  }
  (* step 750: hGRIND_even 210033642 *)
  apply (hsteps_trans _ (HB [27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 221248227 1 420067288 ((2, 2) :: (226818867, 2) :: (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    rewrite NUM71X145.
    rewrite NUM71X146.
    apply (hGRIND_even 210033642 [27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 221248227 ((226818867, 2) :: (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); [exact P71u750 | exact P71s750].
  }
  (* step 751: P TUP2_1 *)
  apply (hsteps_trans _ (HC [221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 420067288 1 2 ((226818865, 2) :: (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    rewrite NUM71X147.
    rewrite NUM71X148.
    rewrite NUM71X149.
    apply (sTUP2_1 [27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 221248227 420067287 226818867 ((1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); closearith.
  }
  (* step 752: P TDN *)
  apply (hsteps_trans _ (HB [221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 420067288 1 4 ((226818865, 2) :: (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    apply (sTDN [221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 420067288 ((226818865, 2) :: (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1).
  }
  (* step 753: sTUP *)
  apply (hsteps_trans _ (HC [221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 420067288 3 2 ((226818863, 2) :: (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)).
  {
    rewrite NUM71X150.
    apply (sTUP [221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 420067288 4 226818865 2 ((1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); closearith.
  }
  (* step 754: CLEANG_odd 113409430 *)
  rewrite NUM71X151.
  rewrite NUM71X152.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) by sec_eq.
  apply (CLEANG_odd 113409430 [221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 420067288 ((1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); exact P71s754.
Qed.

(* CASCADE71ai: steps 755-755 of the CASCADE71 chain. *)
