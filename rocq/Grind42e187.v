Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 267). *)
Lemma NUM74X550 : 41945310 = 41945311 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
