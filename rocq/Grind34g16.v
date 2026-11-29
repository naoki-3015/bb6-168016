(* ================================================================= *)
(* Phase 66: CASCADE66 segments CASCADE66af. *)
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
               Grind34e10 Grind34e5 Grind34e6 Grind34e7 Grind34g15.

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

Lemma CASCADE66af : forall w,
  hsteps (HB [44426; 5695; 2848; 203; 20] 256226 1 412641 ((604063, 2) :: (1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)
         (HB [256226; 44426; 5695; 2848; 203; 20] 412640 1 604062 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1).
Proof.
  intro w.
  (* step 1102: sTUP *)
  apply (hsteps_trans _ (HC [44426; 5695; 2848; 203; 20] 256226 412640 2 ((604061, 2) :: (1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X103.
    rewrite NUM66X104.
    apply (sTUP [44426; 5695; 2848; 203; 20] 256226 412641 604063 2 ((1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 1103: hGRIND_even 206318 *)
  apply (hsteps_trans _ (HB [44426; 5695; 2848; 203; 20] 256225 1 412640 ((2, 2) :: (604061, 2) :: (1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X105.
    rewrite NUM66X106.
    apply (hGRIND_even 206318 [44426; 5695; 2848; 203; 20] 256225 ((604061, 2) :: (1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 1104: P TUP2_1 *)
  apply (hsteps_trans _ (HC [256226; 44426; 5695; 2848; 203; 20] 412640 1 2 ((604059, 2) :: (1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X107.
    rewrite NUM66X108.
    rewrite NUM66X109.
    apply (sTUP2_1 [44426; 5695; 2848; 203; 20] 256225 412639 604061 ((1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 1105: P TDN *)
  apply (hsteps_trans _ (HB [256226; 44426; 5695; 2848; 203; 20] 412640 1 4 ((604059, 2) :: (1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    apply (sTDN [256226; 44426; 5695; 2848; 203; 20] 412640 ((604059, 2) :: (1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1).
  }
  (* step 1106: sTUP *)
  apply (hsteps_trans _ (HC [256226; 44426; 5695; 2848; 203; 20] 412640 3 2 ((604057, 2) :: (1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X110.
    apply (sTUP [256226; 44426; 5695; 2848; 203; 20] 412640 4 604059 2 ((1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 1107: CLEANG_odd 302027 *)
  rewrite NUM66X111.
  rewrite NUM66X112.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) by sec_eq.
  apply (CLEANG_odd 302027 [256226; 44426; 5695; 2848; 203; 20] 412640 ((1, 1) :: repeat (1, 2) 2511758 ++ (4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
Qed.

(* CASCADE66ag: steps 1108-1108 of the CASCADE66 chain. *)
