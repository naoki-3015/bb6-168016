(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67dw. *)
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
               Grind35e23 Grind35e45 Grind35e6 Grind35m1 Grind35m2 Grind35g78.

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

Lemma CASCADE67dw : forall w,
  hsteps (HB [766483; 450144; 65401; 9011; 1391; 225; 48; 5] 5914039 1 9541647 ((2181329, 2) :: (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 9541646 1 2181328 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  (* step 3707: sTUP *)
  apply (hsteps_trans _ (HC [766483; 450144; 65401; 9011; 1391; 225; 48; 5] 5914039 9541646 2 ((2181327, 2) :: (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X469.
    rewrite NUM67X470.
    apply (sTUP [766483; 450144; 65401; 9011; 1391; 225; 48; 5] 5914039 9541647 2181329 2 ((1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 3708: hGRIND_even 4770821 *)
  apply (hsteps_trans _ (HB [766483; 450144; 65401; 9011; 1391; 225; 48; 5] 5914038 1 9541646 ((2, 2) :: (2181327, 2) :: (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X471.
    rewrite NUM67X472.
    apply (hGRIND_even 4770821 [766483; 450144; 65401; 9011; 1391; 225; 48; 5] 5914038 ((2181327, 2) :: (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); [exact P67u3708 | exact P67s3708].
  }
  (* step 3709: P TUP2_1 *)
  apply (hsteps_trans _ (HC [5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 9541646 1 2 ((2181325, 2) :: (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X473.
    rewrite NUM67X474.
    rewrite NUM67X475.
    apply (sTUP2_1 [766483; 450144; 65401; 9011; 1391; 225; 48; 5] 5914038 9541645 2181327 ((1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 3710: P TDN *)
  apply (hsteps_trans _ (HB [5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 9541646 1 4 ((2181325, 2) :: (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    apply (sTDN [5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 9541646 ((2181325, 2) :: (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
  }
  (* step 3711: sTUP *)
  apply (hsteps_trans _ (HC [5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 9541646 3 2 ((2181323, 2) :: (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X476.
    apply (sTUP [5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 9541646 4 2181325 2 ((1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 3712: CLEANG_odd 1090660 *)
  rewrite NUM67X477.
  rewrite NUM67X478.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) by sec_eq.
  apply (CLEANG_odd 1090660 [5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 9541646 ((1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); exact P67s3712.
Qed.

(* CASCADE67dx: steps 3713-3713 of the CASCADE67 chain. *)
