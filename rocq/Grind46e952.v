Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 872). *)
Lemma NUM78X3178 : 105684740 = 105684742 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
