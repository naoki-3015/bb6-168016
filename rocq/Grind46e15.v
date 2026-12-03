Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1010). *)
Lemma NUM78X4082 : 60678046 = S 60678045.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
