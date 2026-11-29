(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69eo. *)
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
               Grind37e15 Grind37e16 Grind37e177 Grind37e178 Grind37e179 Grind37e180 Grind37e28 Grind37e29 Grind37e30 Grind37e31 Grind37e32 Grind37e33 Grind37e34 Grind37m16 Grind37m20 Grind37m21 Grind37g93.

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

Lemma CASCADE69eo : forall w,
  hsteps (HB [12273606; 1641096; 353165; 198971; 25331; 2255; 93; 50; 14; 5] 125120454 1 218388371 ((93320206, 2) :: (1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)
         (HB [218388371; 125120454; 12273606; 1641096; 353165; 198971; 25331; 2255; 93; 50; 14; 5] 93320205 1 3 (repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  (* step 3876: sTUP *)
  apply (hsteps_trans _ (HC [12273606; 1641096; 353165; 198971; 25331; 2255; 93; 50; 14; 5] 125120454 218388370 2 ((93320204, 2) :: (1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X574.
    rewrite NUM69X575.
    apply (sTUP [12273606; 1641096; 353165; 198971; 25331; 2255; 93; 50; 14; 5] 125120454 218388371 93320206 2 ((1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 3877: hGRIND_even 109194183 *)
  apply (hsteps_trans _ (HB [12273606; 1641096; 353165; 198971; 25331; 2255; 93; 50; 14; 5] 125120453 1 218388370 ((2, 2) :: (93320204, 2) :: (1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X576.
    rewrite NUM69X577.
    apply (hGRIND_even 109194183 [12273606; 1641096; 353165; 198971; 25331; 2255; 93; 50; 14; 5] 125120453 ((93320204, 2) :: (1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); [exact P69u3877 | exact P69s3877].
  }
  (* step 3878: P TUP2_1 *)
  apply (hsteps_trans _ (HC [125120454; 12273606; 1641096; 353165; 198971; 25331; 2255; 93; 50; 14; 5] 218388370 1 2 ((93320202, 2) :: (1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X578.
    rewrite NUM69X579.
    rewrite NUM69X580.
    apply (sTUP2_1 [12273606; 1641096; 353165; 198971; 25331; 2255; 93; 50; 14; 5] 125120453 218388369 93320204 ((1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 3879: P TDN *)
  apply (hsteps_trans _ (HB [125120454; 12273606; 1641096; 353165; 198971; 25331; 2255; 93; 50; 14; 5] 218388370 1 4 ((93320202, 2) :: (1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    apply (sTDN [125120454; 12273606; 1641096; 353165; 198971; 25331; 2255; 93; 50; 14; 5] 218388370 ((93320202, 2) :: (1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
  }
  (* step 3880: sTUP *)
  apply (hsteps_trans _ (HC [125120454; 12273606; 1641096; 353165; 198971; 25331; 2255; 93; 50; 14; 5] 218388370 3 2 ((93320200, 2) :: (1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X581.
    apply (sTUP [125120454; 12273606; 1641096; 353165; 198971; 25331; 2255; 93; 50; 14; 5] 218388370 4 93320202 2 ((1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 3881: CLEANG_even 46660099 *)
  apply (hsteps_trans _ (HB [125120454; 12273606; 1641096; 353165; 198971; 25331; 2255; 93; 50; 14; 5] 218388370 1 93320204 ((2, 2) :: (1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X582.
    rewrite NUM69X583.
    apply (CLEANG_even 46660099 [125120454; 12273606; 1641096; 353165; 198971; 25331; 2255; 93; 50; 14; 5] 218388370 ((1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); exact P69s3881.
  }
  (* step 3882: P TRANS2_1 *)
  rewrite NUM69X584.
  rewrite NUM69X585.
  rewrite NUM69X586.
  apply (sTRANS2_1 [125120454; 12273606; 1641096; 353165; 198971; 25331; 2255; 93; 50; 14; 5] 218388370 93320203 1 (repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
Qed.

(* CASCADE69ep: steps 3883-3883 of the CASCADE69 chain. *)
