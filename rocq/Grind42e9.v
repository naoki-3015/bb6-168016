Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 106). *)
Lemma NUM74X976 : 1237775649 = 1237775651 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
