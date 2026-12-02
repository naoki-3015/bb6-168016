Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 134). *)
Lemma NUM76X442 : 1685617848 = S 1685617847.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
