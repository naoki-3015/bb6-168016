Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 131). *)
Lemma NUM76X420 : 1685617848 = 1685617849 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
