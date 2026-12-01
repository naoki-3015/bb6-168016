Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 105). *)
Lemma NUM74X984 : 1237775650 = 2 * 618887821 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
