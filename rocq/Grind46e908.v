Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 832). *)
Lemma NUM78X4172 : 129317146 = S 129317145.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
