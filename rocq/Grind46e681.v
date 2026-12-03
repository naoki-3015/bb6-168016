Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 628). *)
Lemma NUM78X1950 : 406977646 = S 406977645.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
