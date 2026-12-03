Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 741). *)
Lemma NUM78X3142 : 227087652 = S 227087651.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
