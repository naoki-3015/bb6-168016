Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1077). *)
Lemma NUM78X3354 : 46773536 = S 46773535.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
