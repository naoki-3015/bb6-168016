Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 160). *)
Lemma NUM74X565 : 320447342 = 2 * 160223669 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
