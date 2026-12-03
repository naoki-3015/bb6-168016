Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 915). *)
Lemma NUM78X4303 : 85246445 = S 85246444.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
