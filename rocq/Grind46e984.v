Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 900). *)
Lemma NUM78X752 : 95402474 = S 95402473.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
