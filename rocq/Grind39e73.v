Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 75). *)
Lemma NUM71X72 : 45751914 = 2 * 22875955 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
