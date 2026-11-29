(* ================================================================= *)
(* Phase 66: CASCADE66 segments CASCADE66k. *)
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
               Grind34e39 Grind34e4 Grind34e42 Grind34m2 Grind34g4.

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

Lemma CASCADE66k : forall w,
  hsteps (HB [277227; 173893; 17999; 13261; 2317; 1211; 35; 20; 0] 1117264 1 1988177 ((3817049, 2) :: (1, 1) :: repeat (1, 2) 9823275 ++ (353558743, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)
         (HB [1117264; 277227; 173893; 17999; 13261; 2317; 1211; 35; 20; 0] 1988176 1 3817048 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 9823275 ++ (353558743, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1).
Proof.
  intro w.
  (* step 385: sTUP *)
  apply (hsteps_trans _ (HC [277227; 173893; 17999; 13261; 2317; 1211; 35; 20; 0] 1117264 1988176 2 ((3817047, 2) :: (1, 1) :: repeat (1, 2) 9823275 ++ (353558743, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X35.
    rewrite NUM66X36.
    apply (sTUP [277227; 173893; 17999; 13261; 2317; 1211; 35; 20; 0] 1117264 1988177 3817049 2 ((1, 1) :: repeat (1, 2) 9823275 ++ (353558743, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 386: hGRIND_even 994086 *)
  apply (hsteps_trans _ (HB [277227; 173893; 17999; 13261; 2317; 1211; 35; 20; 0] 1117263 1 1988176 ((2, 2) :: (3817047, 2) :: (1, 1) :: repeat (1, 2) 9823275 ++ (353558743, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X37.
    rewrite NUM66X38.
    apply (hGRIND_even 994086 [277227; 173893; 17999; 13261; 2317; 1211; 35; 20; 0] 1117263 ((3817047, 2) :: (1, 1) :: repeat (1, 2) 9823275 ++ (353558743, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 387: P TUP2_1 *)
  apply (hsteps_trans _ (HC [1117264; 277227; 173893; 17999; 13261; 2317; 1211; 35; 20; 0] 1988176 1 2 ((3817045, 2) :: (1, 1) :: repeat (1, 2) 9823275 ++ (353558743, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X39.
    rewrite NUM66X40.
    rewrite NUM66X41.
    apply (sTUP2_1 [277227; 173893; 17999; 13261; 2317; 1211; 35; 20; 0] 1117263 1988175 3817047 ((1, 1) :: repeat (1, 2) 9823275 ++ (353558743, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 388: P TDN *)
  apply (hsteps_trans _ (HB [1117264; 277227; 173893; 17999; 13261; 2317; 1211; 35; 20; 0] 1988176 1 4 ((3817045, 2) :: (1, 1) :: repeat (1, 2) 9823275 ++ (353558743, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    apply (sTDN [1117264; 277227; 173893; 17999; 13261; 2317; 1211; 35; 20; 0] 1988176 ((3817045, 2) :: (1, 1) :: repeat (1, 2) 9823275 ++ (353558743, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1).
  }
  (* step 389: sTUP *)
  apply (hsteps_trans _ (HC [1117264; 277227; 173893; 17999; 13261; 2317; 1211; 35; 20; 0] 1988176 3 2 ((3817043, 2) :: (1, 1) :: repeat (1, 2) 9823275 ++ (353558743, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X42.
    apply (sTUP [1117264; 277227; 173893; 17999; 13261; 2317; 1211; 35; 20; 0] 1988176 4 3817045 2 ((1, 1) :: repeat (1, 2) 9823275 ++ (353558743, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 390: CLEANG_odd 1908520 *)
  rewrite NUM66X43.
  rewrite NUM66X44.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 9823275 ++ (353558743, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 9823275 ++ (353558743, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) by sec_eq.
  apply (CLEANG_odd 1908520 [1117264; 277227; 173893; 17999; 13261; 2317; 1211; 35; 20; 0] 1988176 ((1, 1) :: repeat (1, 2) 9823275 ++ (353558743, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); exact P66s390.
Qed.

(* CASCADE66l: steps 391-391 of the CASCADE66 chain. *)
