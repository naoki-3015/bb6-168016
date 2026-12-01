Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 99). *)
Lemma NUM74X286 : 1536118020 = 2 * 768059009 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
