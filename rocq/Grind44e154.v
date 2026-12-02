Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 237). *)
Lemma NUM76X1128 : 173231471 = 2 * 86615734 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
