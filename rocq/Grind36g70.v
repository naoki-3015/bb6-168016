(* ================================================================= *)
(* Phase 68: CASCADE68 segments CASCADE68dn. *)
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
               Grind36e2 Grind36e3 Grind36e4 Grind36e45 Grind36e5 Grind36e56 Grind36e6 Grind36e60 Grind36e62 Grind36e7 Grind36m1 Grind36m2 Grind36m3 Grind36g69.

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

Lemma CASCADE68dn : forall w,
  hsteps (HB [799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 4658305774 1 7602179253 ((5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)
         (HB [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 7602179252 1 5585562712 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1).
Proof.
  intro w.
  (* step 3550: sTUP *)
  apply (hsteps_trans _ (HC [799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 4658305774 7602179252 2 ((5585562711, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)).
  {
    rewrite NUM68X399.
    rewrite NUM68X400.
    apply (sTUP [799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 4658305774 7602179253 5585562713 2 ((1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); closearith.
  }
  (* step 3551: hGRIND_even 3801089624 *)
  apply (hsteps_trans _ (HB [799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 4658305773 1 7602179252 ((2, 2) :: (5585562711, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)).
  {
    rewrite NUM68X401.
    rewrite NUM68X402.
    apply (hGRIND_even 3801089624 [799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 4658305773 ((5585562711, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); [exact P68u3551 | exact P68s3551].
  }
  (* step 3552: P TUP2_1 *)
  apply (hsteps_trans _ (HC [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 7602179252 1 2 ((5585562709, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)).
  {
    rewrite NUM68X403.
    rewrite NUM68X404.
    rewrite NUM68X405.
    apply (sTUP2_1 [799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 4658305773 7602179251 5585562711 ((1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); closearith.
  }
  (* step 3553: P TDN *)
  apply (hsteps_trans _ (HB [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 7602179252 1 4 ((5585562709, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)).
  {
    apply (sTDN [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 7602179252 ((5585562709, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1).
  }
  (* step 3554: sTUP *)
  apply (hsteps_trans _ (HC [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 7602179252 3 2 ((5585562707, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)).
  {
    rewrite NUM68X406.
    apply (sTUP [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 7602179252 4 5585562709 2 ((1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); closearith.
  }
  (* step 3555: CLEANG_odd 2792781352 *)
  rewrite NUM68X407.
  rewrite NUM68X408.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 23522070580 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) by sec_eq.
  apply (CLEANG_odd 2792781352 [4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 7602179252 ((1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); exact P68s3555.
Qed.

(* CASCADE68do: steps 3556-3556 of the CASCADE68 chain. *)
