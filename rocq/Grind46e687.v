Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 633). *)
Lemma NUM78X1415 : 366381346 = S 366381345.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
