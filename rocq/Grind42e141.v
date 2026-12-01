Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 225). *)
Lemma NUM74X274 : 82500689 = 2 * 41250343 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
