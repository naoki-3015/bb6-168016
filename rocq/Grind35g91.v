(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67ei. *)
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
               Grind35e10 Grind35e11 Grind35e13 Grind35e14 Grind35e15 Grind35e16 Grind35e2 Grind35e3 Grind35e4 Grind35e5 Grind35e74 Grind35e75 Grind35e9 Grind35m1 Grind35m2 Grind35m3 Grind35g90.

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

Lemma CASCADE67ei : forall w,
  hsteps (HB [194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 2024837306 1 3801089625 ((1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [3801089625; 2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 1426706677 1 3 (repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  (* step 3734: sTUP *)
  apply (hsteps_trans _ (HC [194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 2024837306 3801089624 2 ((1426706676, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X505.
    rewrite NUM67X506.
    apply (sTUP [194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 2024837306 3801089625 1426706678 2 ((1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 3735: hGRIND_even 1900544810 *)
  apply (hsteps_trans _ (HB [194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 2024837305 1 3801089624 ((2, 2) :: (1426706676, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X507.
    rewrite NUM67X508.
    apply (hGRIND_even 1900544810 [194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 2024837305 ((1426706676, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); [exact P67u3735 | exact P67s3735].
  }
  (* step 3736: P TUP2_1 *)
  apply (hsteps_trans _ (HC [2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 3801089624 1 2 ((1426706674, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X509.
    rewrite NUM67X510.
    rewrite NUM67X511.
    apply (sTUP2_1 [194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 2024837305 3801089623 1426706676 ((1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 3737: P TDN *)
  apply (hsteps_trans _ (HB [2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 3801089624 1 4 ((1426706674, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    apply (sTDN [2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 3801089624 ((1426706674, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
  }
  (* step 3738: sTUP *)
  apply (hsteps_trans _ (HC [2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 3801089624 3 2 ((1426706672, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X512.
    apply (sTUP [2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 3801089624 4 1426706674 2 ((1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 3739: CLEANG_even 713353335 *)
  apply (hsteps_trans _ (HB [2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 3801089624 1 1426706676 ((2, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X513.
    rewrite NUM67X514.
    apply (CLEANG_even 713353335 [2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 3801089624 ((1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); exact P67s3739.
  }
  (* step 3740: P TRANS2_1 *)
  rewrite NUM67X515.
  rewrite NUM67X516.
  rewrite NUM67X517.
  apply (sTRANS2_1 [2024837306; 194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 3801089624 1426706675 1 (repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67ej: steps 3741-3741 of the CASCADE67 chain. *)
