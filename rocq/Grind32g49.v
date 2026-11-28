(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64co. *)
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
               Grind32e23 Grind32e45 Grind32e56 Grind32m1 Grind32g48.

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

Lemma CASCADE64co : forall w,
  hsteps (HB [994087; 525874; 62734; 13141; 6734; 532; 64; 5] 5805225 1 9823275 ((3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3270553 1 3 (repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  (* step 3057: sTUP *)
  apply (hsteps_trans _ (HC [994087; 525874; 62734; 13141; 6734; 532; 64; 5] 5805225 9823274 2 ((3270552, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X348.
    rewrite NUM64X349.
    apply (sTUP [994087; 525874; 62734; 13141; 6734; 532; 64; 5] 5805225 9823275 3270554 2 ((1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 3058: hGRIND_even 4911635 *)
  apply (hsteps_trans _ (HB [994087; 525874; 62734; 13141; 6734; 532; 64; 5] 5805224 1 9823274 ((2, 2) :: (3270552, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X350.
    rewrite NUM64X351.
    apply (hGRIND_even 4911635 [994087; 525874; 62734; 13141; 6734; 532; 64; 5] 5805224 ((3270552, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); [exact P64u3058 | exact P64s3058].
  }
  (* step 3059: P TUP2_1 *)
  apply (hsteps_trans _ (HC [5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 9823274 1 2 ((3270550, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X352.
    rewrite NUM64X353.
    rewrite NUM64X354.
    apply (sTUP2_1 [994087; 525874; 62734; 13141; 6734; 532; 64; 5] 5805224 9823273 3270552 ((1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 3060: P TDN *)
  apply (hsteps_trans _ (HB [5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 9823274 1 4 ((3270550, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    apply (sTDN [5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 9823274 ((3270550, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
  }
  (* step 3061: sTUP *)
  apply (hsteps_trans _ (HC [5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 9823274 3 2 ((3270548, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X355.
    apply (sTUP [5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 9823274 4 3270550 2 ((1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 3062: CLEANG_even 1635273 *)
  apply (hsteps_trans _ (HB [5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 9823274 1 3270552 ((2, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X356.
    rewrite NUM64X357.
    apply (CLEANG_even 1635273 [5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 9823274 ((1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); exact P64s3062.
  }
  (* step 3063: P TRANS2_1 *)
  rewrite NUM64X358.
  rewrite NUM64X359.
  rewrite NUM64X360.
  apply (sTRANS2_1 [5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 9823274 3270551 1 (repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
Qed.

(* CASCADE64cp: steps 3064-3064 of the CASCADE64 chain. *)
