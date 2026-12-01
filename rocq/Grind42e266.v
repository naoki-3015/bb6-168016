Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 95). *)
Lemma NUM74X287 : 1536118024 = 2 * 768059009 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
