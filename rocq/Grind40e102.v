Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 190). *)
Lemma NUM72X706 : 194488184 = 2 * 97244090 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
