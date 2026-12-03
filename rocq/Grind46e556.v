Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 515). *)
Lemma NUM78X1952 : 777332040 = 777332042 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
