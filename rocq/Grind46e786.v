Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 722). *)
Lemma NUM78X1973 : 246371164 = 246371166 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
