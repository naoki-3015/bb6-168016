Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 212). *)
Lemma NUM72X761 : 97572060 = 2 * 10019333 + 77533394.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
