Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 109). *)
Lemma NUM69X774 : 130744072 = 130744074 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
