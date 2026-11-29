(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69j. *)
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
               Grind37e114 Grind37e123 Grind37e129 Grind37g5.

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

Lemma CASCADE69j : forall w,
  hsteps (HB [56159; 29278; 2518; 264; 35; 20; 0] 278418 1 448801 ((695005, 2) :: (1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)
         (HB [278418; 56159; 29278; 2518; 264; 35; 20; 0] 448800 1 695004 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  (* step 223: sTUP *)
  apply (hsteps_trans _ (HC [56159; 29278; 2518; 264; 35; 20; 0] 278418 448800 2 ((695003, 2) :: (1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X50.
    rewrite NUM69X51.
    apply (sTUP [56159; 29278; 2518; 264; 35; 20; 0] 278418 448801 695005 2 ((1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 224: hGRIND_even 224398 *)
  apply (hsteps_trans _ (HB [56159; 29278; 2518; 264; 35; 20; 0] 278417 1 448800 ((2, 2) :: (695003, 2) :: (1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X52.
    rewrite NUM69X53.
    apply (hGRIND_even 224398 [56159; 29278; 2518; 264; 35; 20; 0] 278417 ((695003, 2) :: (1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 225: P TUP2_1 *)
  apply (hsteps_trans _ (HC [278418; 56159; 29278; 2518; 264; 35; 20; 0] 448800 1 2 ((695001, 2) :: (1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X54.
    rewrite NUM69X55.
    rewrite NUM69X56.
    apply (sTUP2_1 [56159; 29278; 2518; 264; 35; 20; 0] 278417 448799 695003 ((1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 226: P TDN *)
  apply (hsteps_trans _ (HB [278418; 56159; 29278; 2518; 264; 35; 20; 0] 448800 1 4 ((695001, 2) :: (1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    apply (sTDN [278418; 56159; 29278; 2518; 264; 35; 20; 0] 448800 ((695001, 2) :: (1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
  }
  (* step 227: sTUP *)
  apply (hsteps_trans _ (HC [278418; 56159; 29278; 2518; 264; 35; 20; 0] 448800 3 2 ((694999, 2) :: (1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X57.
    apply (sTUP [278418; 56159; 29278; 2518; 264; 35; 20; 0] 448800 4 695001 2 ((1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 228: CLEANG_odd 347498 *)
  rewrite NUM69X58.
  rewrite NUM69X59.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) by sec_eq.
  apply (CLEANG_odd 347498 [278418; 56159; 29278; 2518; 264; 35; 20; 0] 448800 ((1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
Qed.

(* CASCADE69k: steps 229-229 of the CASCADE69 chain. *)
