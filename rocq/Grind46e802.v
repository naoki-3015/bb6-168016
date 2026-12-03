Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 737). *)
Lemma NUM78X2294 : 228890632 = S 228890631.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
