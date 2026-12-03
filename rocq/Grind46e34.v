Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1028). *)
Lemma NUM78X4650 : 55903909 = S 55903908.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
