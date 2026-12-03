Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 651). *)
Lemma NUM78X2769 : 345127138 = S 345127137.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
