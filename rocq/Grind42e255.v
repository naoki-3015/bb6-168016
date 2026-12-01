Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 85). *)
Lemma NUM74X701 : 2690284109 = 2 * 726254229 + 1237775651.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
