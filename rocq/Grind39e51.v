Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 55). *)
Lemma NUM71X84 : 170533572 = 2 * 85266784 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
