Require Import Arith Lia.
Require Import Grind35h.
Lemma P67u427 : 1 <= 862536379.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P67s422 : 19705659 + 2 <= 23614056.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
