Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 797). *)
Lemma NUM78X2933 : 170975411 = 2 * 80027080 + 10921251.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
