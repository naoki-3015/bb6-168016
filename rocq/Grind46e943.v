Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 864). *)
Lemma NUM78X3075 : 108196546 = S 108196545.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
