(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69a. *)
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
               Grind37e1 Grind37e109 Grind37e110 Grind37e137 Grind37e138 Grind37e139 Grind37e149 Grind37e98 Grind37m11 Grind37rep.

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

Lemma CASCADE69a : forall w,
  hsteps (HC [31124249834; 4658305774; 799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 0 3 2 (repeat (1, 2) 52629703874 ++ w) 1)
         (HB [65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 506611408 1 799795987 (repeat (1, 2) 4658305774 ++ (21807638284, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  (* step 1: P PX2A *)
  apply (hsteps_trans _ (HC [799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 4658305773 31124249832 2 ((1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69ta1. rewrite NUM69ta2. rewrite NUM69ta3.
    replace ((1, 1) :: repeat (1, 2) 52629703876 ++ w)
      with ((1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 52629703874 ++ w)
      by (apply REP69a).
    exact (hsteps_step _ _ _ (hPX2A 31124249831 4658305773 [799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] (repeat (1, 2) 52629703874 ++ w) 1) (hsteps_refl _)).
  }
  (* step 2: P PUSH *)
  apply (hsteps_trans _ (HC [799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 4658305772 1 2 ((31124249830, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X1.
    rewrite NUM69X2.
    apply (sPUSH [799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 4658305772 31124249832 ((1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 3: P TDN *)
  apply (hsteps_trans _ (HB [799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 4658305772 1 4 ((31124249830, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    apply (sTDN [799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 4658305772 ((31124249830, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
  }
  (* step 4: sTUP *)
  apply (hsteps_trans _ (HC [799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 4658305772 3 2 ((31124249828, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X3.
    apply (sTUP [799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 4658305772 4 31124249830 2 ((1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 5: DIPGRIND 4658305772 21807638284 *)
  apply (hsteps_trans _ (HC [799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 0 3 2 (repeat (1, 2) 4658305772 ++ (21807638284, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X4.
    apply (DIPGRIND 4658305772 21807638284 [799795985; 506611408; 65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] ((1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 6: P PX2A *)
  apply (hsteps_trans _ (HC [65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 506611407 799795983 2 ((1, 1) :: repeat (1, 2) 4658305774 ++ (21807638284, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69tb1. rewrite NUM69tb2. rewrite NUM69tb3.
    replace ((1, 1) :: repeat (1, 2) 4658305774 ++ (21807638284, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w)
      with ((1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4658305772 ++ (21807638284, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w)
      by (apply REP69b).
    exact (hsteps_step _ _ _ (hPX2A 799795982 506611407 [65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] (repeat (1, 2) 4658305772 ++ (21807638284, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1) (hsteps_refl _)).
  }
  (* step 7: hGRIND 399897990 *)
  apply (hsteps_trans _ (HB [65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 506611407 1 799795986 ((1, 1) :: repeat (1, 2) 4658305774 ++ (21807638284, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X5.
    rewrite NUM69X6.
    apply (hGRIND 399897990 [65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 506611407 ((1, 1) :: repeat (1, 2) 4658305774 ++ (21807638284, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); exact P69s7.
  }
  (* step 8: P POP *)
  rewrite NUM69X7.
  rewrite NUM69X8.
  apply (sPOP1 [65147335; 18363891; 10856905; 1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 506611407 799795986 (repeat (1, 2) 4658305774 ++ (21807638284, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
Qed.

(* CASCADE69b: steps 9-9 of the CASCADE69 chain. *)
