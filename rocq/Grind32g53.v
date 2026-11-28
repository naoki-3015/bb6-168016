(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64cs. *)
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
               Grind32e2 Grind32e3 Grind32e4 Grind32e46 Grind32e47 Grind32e48 Grind32e49 Grind32e5 Grind32e50 Grind32e58 Grind32m1 Grind32m2 Grind32m3 Grind32g52.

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

Lemma CASCADE64cs : forall w,
  hsteps (HB [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 335853941 1 523424151 ((56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 523424150 1 56957930 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  (* step 3073: sTUP *)
  apply (hsteps_trans _ (HC [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 335853941 523424150 2 ((56957929, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X374.
    rewrite NUM64X375.
    apply (sTUP [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 335853941 523424151 56957931 2 ((1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 3074: hGRIND_even 261712073 *)
  apply (hsteps_trans _ (HB [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 335853940 1 523424150 ((2, 2) :: (56957929, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X376.
    rewrite NUM64X377.
    apply (hGRIND_even 261712073 [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 335853940 ((56957929, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); [exact P64u3074 | exact P64s3074].
  }
  (* step 3075: P TUP2_1 *)
  apply (hsteps_trans _ (HC [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 523424150 1 2 ((56957927, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X378.
    rewrite NUM64X379.
    rewrite NUM64X380.
    apply (sTUP2_1 [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 335853940 523424149 56957929 ((1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 3076: P TDN *)
  apply (hsteps_trans _ (HB [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 523424150 1 4 ((56957927, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    apply (sTDN [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 523424150 ((56957927, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
  }
  (* step 3077: sTUP *)
  apply (hsteps_trans _ (HC [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 523424150 3 2 ((56957925, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X381.
    apply (sTUP [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 523424150 4 56957927 2 ((1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 3078: CLEANG_odd 28478961 *)
  rewrite NUM64X382.
  rewrite NUM64X383.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 1191297120 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) by sec_eq.
  apply (CLEANG_odd 28478961 [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 523424150 ((1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); exact P64s3078.
Qed.

(* CASCADE64ct: steps 3079-3079 of the CASCADE64 chain. *)
