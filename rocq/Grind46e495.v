Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 460). *)
Lemma NUM78X759 : 1084211910 = S 1084211909.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
