Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1013). *)
Lemma NUM78X263 : 59688366 = S 59688365.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
