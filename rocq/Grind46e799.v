Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 734). *)
Lemma NUM78X2295 : 228890633 = S (S 228890631).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
