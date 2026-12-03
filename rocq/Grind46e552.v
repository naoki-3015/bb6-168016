Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 511). *)
Lemma NUM78X1957 : 777332043 = S (S 777332041).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
