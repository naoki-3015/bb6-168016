(* ================================================================= *)
(* Phase 66: CASCADE66 segments CASCADE66aj. *)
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
               Grind34e34 Grind34e38 Grind34e40 Grind34m1 Grind34m2 Grind34g19.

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

Lemma CASCADE66aj : forall w,
  hsteps (HB [256226; 44426; 5695; 2848; 203; 20] 2924400 1 5627581 ((4553405, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)
         (HB [2924400; 256226; 44426; 5695; 2848; 203; 20] 5627580 1 4553404 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1).
Proof.
  intro w.
  (* step 1111: sTUP *)
  apply (hsteps_trans _ (HC [256226; 44426; 5695; 2848; 203; 20] 2924400 5627580 2 ((4553403, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X115.
    rewrite NUM66X116.
    apply (sTUP [256226; 44426; 5695; 2848; 203; 20] 2924400 5627581 4553405 2 ((1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 1112: hGRIND_even 2813788 *)
  apply (hsteps_trans _ (HB [256226; 44426; 5695; 2848; 203; 20] 2924399 1 5627580 ((2, 2) :: (4553403, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X117.
    rewrite NUM66X118.
    apply (hGRIND_even 2813788 [256226; 44426; 5695; 2848; 203; 20] 2924399 ((4553403, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); [exact P66u1112 | exact P66s1112].
  }
  (* step 1113: P TUP2_1 *)
  apply (hsteps_trans _ (HC [2924400; 256226; 44426; 5695; 2848; 203; 20] 5627580 1 2 ((4553401, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X119.
    rewrite NUM66X120.
    rewrite NUM66X121.
    apply (sTUP2_1 [256226; 44426; 5695; 2848; 203; 20] 2924399 5627579 4553403 ((1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 1114: P TDN *)
  apply (hsteps_trans _ (HB [2924400; 256226; 44426; 5695; 2848; 203; 20] 5627580 1 4 ((4553401, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    apply (sTDN [2924400; 256226; 44426; 5695; 2848; 203; 20] 5627580 ((4553401, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1).
  }
  (* step 1115: sTUP *)
  apply (hsteps_trans _ (HC [2924400; 256226; 44426; 5695; 2848; 203; 20] 5627580 3 2 ((4553399, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X122.
    apply (sTUP [2924400; 256226; 44426; 5695; 2848; 203; 20] 5627580 4 4553401 2 ((1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 1116: CLEANG_odd 2276698 *)
  rewrite NUM66X123.
  rewrite NUM66X124.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) by sec_eq.
  apply (CLEANG_odd 2276698 [2924400; 256226; 44426; 5695; 2848; 203; 20] 5627580 ((1, 1) :: repeat (1, 2) 23463602 ++ (306631537, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); exact P66s1116.
Qed.

(* CASCADE66ak: steps 1117-1117 of the CASCADE66 chain. *)
