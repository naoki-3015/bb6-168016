Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 233). *)
Lemma NUM76X1129 : 173231476 = 2 * 86615734 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
