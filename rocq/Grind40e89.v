Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 179). *)
Lemma NUM72X202 : 206783965 = 206783967 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
