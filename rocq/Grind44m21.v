Require Import Arith Lia.
Require Import Grind44h.
Lemma P76s5738 : 1757682908 <= 2198967368.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
