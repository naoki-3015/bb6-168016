Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 794). *)
Lemma NUM78X2926 : 170975415 = 170975417 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
