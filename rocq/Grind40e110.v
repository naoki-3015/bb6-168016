Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 198). *)
Lemma NUM72X276 : 161636687 = 2 * 45147278 + 71342131.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
